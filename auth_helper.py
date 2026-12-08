import csv
import time
import pdb
import logging
import requests
from datetime import datetime
from requests.exceptions import Timeout,HTTPError,RequestException
import json
from json.decoder import JSONDecodeError
import xml.etree.ElementTree as ET
from xml.sax._exceptions import SAXParseException
from datetime import timedelta, date
from copy import deepcopy
from rapidfuzz import fuzz, utils 
from pymarc import MARCReader, Field, Record, Subfield, MARCWriter, parse_xml_to_array, parse_xml
from pymarc.exceptions import FieldNotFound, WriteNeedsRecord
from rdflib import Graph, Namespace
from io import BytesIO, StringIO
import unicodedata


class APIHandler(object):
    def __init__(self):
        self.lc_search = 'https://id.loc.gov/authorities/names/suggest2/?q='
        self.lc_subject_search = 'https://id.loc.gov/authorities/subjects/suggest2/?q='
        self.lc_genre_search = 'https://id.loc.gov/authorities/genreForms/suggest2/?q='
        self.lc_label_update = 'https://id.loc.gov/authorities/names/activitystreams/label-updates/1.json'
        self.crawl_delay = 3 #see https://id.loc.gov/robots.txt
        self.timeout = (3.05,25)
        self.headers = {
                'User-Agent':'MnMHCL-AuthHelper',
                'From': 'pharrington@hclib.org'
            }
        self.bibframe_ns = Namespace('http://id.loc.gov/ontologies/bflc/')#
        self.mads_ns = Namespace('http://www.loc.gov/mads/rdf/v1#')
    
    def _get_rdfType(self,field:Field) -> str:
        ''' Takes a Field to be searched and extracts the MARC tag to determine the scope of the LCNAF search.
        Uses MARC tag as key for rdf_dict except for defined cases under try block.
        If non-controllable tag found, returns blank string
        [

        '''
        rdf_dict = {
        '100': 'PersonalName',
        '110': 'CorporateName',
        '110t': 'NameTitle',
        '111': 'CorporateName',
        '130': 'Title',
        '151': 'Geographic',
        '155': 'GenreForm',
        '600': 'PersonalName',
        '610': 'CorporateName',
        '610t': 'NameTitle',
        '650': 'Topic',
        '650c': 'ComplexSubject',
        '700': 'PersonalName',
        '700t': 'NameTitle',
        '710': 'CorporateName',
        '710t': 'NameTitle',
        '800': 'NameTitle',
        '830': 'Title'
        }
        complex_tags = ['v','x','y','z']
        #if any(t in subfield_codes for t in complex_tags):
        field_tag = field.tag
        subfield_list = list(field.subfields_as_dict().keys())
        rdf_type = ''
        try:
            if field_tag == '700' and 't' in subfield_list:
                rdf_type = rdf_dict['700t']
                return rdf_type
            if field_tag == '650' and any(t in subfield_list for t in complex_tags):
                rdf_type = rdf_dict['650c']
                return rdf_type
            if field_tag == '610' and 't' in subfield_list:
                rdf_type = rdf_dict['610t']
                return rdf_type
            if field_tag == '110' and 't' in subfield_list:
                rdf_type = rdf_dict['110t']
                return rdf_type
            else:
                rdf_type = rdf_dict[field_tag]
                return rdf_type
        except KeyError:
            print('Invalid field tag input!')
            print(field_tag)
            return rdf_type
            pass
    
    def _build_search_field(self,marc_tag:str,heading:str):
        '''
        Takes string from CSV and parses subfield delimiters to build a field object to use in determining value for rdfType and populating search of id.loc.gov. Building field allows script to differentiate between name + subdivision headings vs those that are just the name. 
        '''
        headings_for_search = [(str(i)[0],str(i)[1:].strip()) for i in heading.split('$')[1:]]#converts string with subfields into tuple with subfield value and subfield data to generate search text for API
        search_field = Field(
            tag = marc_tag
            )
        for i in headings_for_search:
            if 'v' not in i[0] or 'x' not in i[0] or 'z' not in i[0]:
                search_field.add_subfield(i[0],i[1])
        return search_field        
    
    def _get_search_text(self,field:Field) -> str:
        '''
        Reads a pymarc Field object and removes subfields e, '1', and '0' and returns a string with wildcards for searching. 
        '''
        d = field.subfields_as_dict()
        l = list(d)
        for_search = '*'.join([d[k][0].strip(',.') for k in l if 'e' not in k and '1' not in k and '0' not in k])
        #for_search = for_search +'*'
        return for_search
    
    def search_lcnaf(self,for_search:Field) -> dict:
        '''
        Takes search field from _build_search_field and queries name index of id.loc.gov. Returns JSON results as dictionary. 
        '''
        #print("sleeping...")
        time.sleep(self.crawl_delay)
        js = {
            'hits':[],
            'count':-1,
            }
        rdf_type = self._get_rdfType(for_search)
        for_search = self._get_search_text(for_search)
        js['q'] = for_search
        search_url = self.lc_search+for_search+'&searchtype=keyword&rdfType='+rdf_type
        try:
            r = requests.get(search_url,timeout=self.timeout,headers=self.headers)
            r.raise_for_status()
            return r.json()
        except requests.exceptions.HTTPError as err:
            if err.response.status_code == 404:
                error_string = "404 error encountered when searching:"+search_url
                js['hits'] = error_string
                return js
        except Timeout:
            error_string = "Request timeout on:"+search_url
            js['hits'] = error_string
            return js
            
    def search_lcsubj(self,for_search) -> dict:
        '''
        Takes search field from _build_search_field and queries subject index of id.loc.gov. Returns JSON results as dictionary. 
        '''
        rdf_type = self._get_rdfType(field)
        search_url = self.lc_subject_search+for_search+'&rdfType='+rdf_type
        try:
            r = requests.get(search_url,timeout=self.timeout,headers=self.headers)
            r.raise_for_status()
            #js = json.loads(r.text)
            print(f"Server response:{r.status_code}")
            return r.json()
        except requests.exceptions.HTTPError as err:
            if err.response.status_code == 404:
                print(f"404 error encountered when searching:{search_url}")
                return {}
            else:
                print(f"Other HTTP error when searching {search_url}")
                return {}
                
    def _get_MARC_from_URI(self,uri:str) -> Record:
        '''
        Takes URI extracted from query results and retrieves as MARCXML serialization. Uses the pymarc parse_xml_to_array method to convert to a pymarc Record object. 
        
        '''
        xml_rec = ''
        try:
            xml = requests.get(uri+'.marcxml.xml',headers=self.headers,timeout=self.timeout)
            xml_rec = parse_xml_to_array(StringIO(xml.text))
            return xml_rec[0]
        except IndexError:
            xml_rec = 'Error retrieving Record object for ' + uri
            return xml_rec
        except SAXParseException:
            xml_rec = 'Error parsing XML for ' + uri
            return xml_rec
        except Timeout:
            xml_rec = 'Timeout when generating authority record for ' + uri
            return xml_rec
        except HTTPError:
            xml_rec = 'HTTP error (code: ' + str(r.status_code) + ') encountered when searching ' + name
            return xml_rec
        except RequestException:
            xml_rec = 'Other exception occured when retrieving authority!'
            return xml_rec
            
        
class LCParser(object):
    def _rank_candidates(self,query,results):
        '''
        Takes query and results of query and assess how well the results match the query text. Ues the rapidfuzz library to conduct string matching. 
        '''
        #logger = logging.getLogger(__name__)
        scored = [] 
        count = results.get('count','')
        results = results.get('hits',[])
        #print(f"Results from _rank_candidates{results}")
        if count > 10:
            results = results[0:10]
        for r in results:
            aap = r['suggestLabel']
            uri = r['uri']
            query_no_wildcards = query.replace('*',' ') #remove wildcards for string comparison 
            score = fuzz.QRatio(query_no_wildcards,aap,processor=utils.default_process)
            scored_results = {'score':score,'result_heading':aap,'auth_uri':uri}
            scored.append(scored_results)
        #sorted_scores = sorted(scored,reverse=True)
        #logger.info(f"Highest ranking results for {query} : {sorted_scores[0]}")
        return scored
    
    def _get_marc_string(self,old_field,tag_number):
        '''
        Used to generate text version of MARC field for use in change_log.
        Takes Field object and MARC tag number (as string) and returns string.
        get_marc_string(Field) -> '1001 $aBrown, Marc,$d 1946-'
        '''
        marc_string = ''
        try:
            indicators = old_field.indicators
            indicators = ''.join(indicators)
            field_dict = old_field.subfields_as_dict()
            check_repeatable = [len(field_dict[k]) for k in field_dict]
            if any(x > 1 for x in check_repeatable):
                vals = [[k,field_dict[k]] for k in field_dict]
                for i in  vals:
                    subf = i[0]
                    val = i[1]
                    if len(val) == 1:
                        sub_string = '$'+subf+val[0]
                        marc_string += sub_string
                    else:
                        pref = '$'+subf
                        tmp = pref.join(val)
                        tmp = '$'+subf+tmp
                        marc_string += tmp
                marc_string = tag_number + indicators + marc_string
                #print('Repetabale marc string: '+marc_string)
                return marc_string
            else:
                subfield_string = ''.join(['$'+k+field_dict[k][0] for k in field_dict])
                marc_string = tag_number + indicators + subfield_string
                #print('Nonrepeated marc string: ' + marc_string)
                return marc_string
        except AttributeError:
            print('Old field value:')
            print(old_field)
            print('Old field type:')
            print(type(old_field))
            pass
        #print(check_repeatable)
    
    def _unsearched_query_results(self,search_field):
        '''
        Returns standard response for unsearched heading. 
        '''
        query_term = 'unsearched'
        sorted_results = ['No Results!']
        best_result = 'N/A'
        uri = 'N/A'
        count = 0
        change_log_results = {'Old Field':search_field,
            'Query term':query_term,
            'Query hits':count,
            'Query Results':sorted_results,
            'Best match':best_result,
            'URI for API':uri}
        return change_log_results
    def parse_lcnaf_results(self,results,marc_tag,search_field):
        '''
        Takes the json results and ranks the canidates, determines the closest match, and retrieves the URI for that closest match. Returns a dictionary called change_log_results that is used to populate a change_log .csv as well as determine which record is to be retrieved and included in the resulting .mrc file. 
        '''
        hits = results.get('hits','')
        query_term = results.get('q','')
        count = results.get('count','')
        sorted_results = ['No Results!']
        best_result = 'N/A'
        uri = 'N/A'
        change_log_results = {'Old Field':search_field,
                'Query term':query_term,
                'Query hits':count,
                'Query Results':sorted_results,
                'Best match':best_result,
                'URI for API':uri}
        #print(search_field)
        #old_marc_string = self._get_marc_string(marc_tag,search_field)
        if count == 0:
            return change_log_results
        else:
            sorted_results = self._rank_candidates(query_term,results)
            best_result = self._get_best_auth_match(sorted_results)
            uri = self._get_uri(best_result)
            change_log_results = {'Old Field':search_field,
                'Query term':query_term,
                'Query hits':count,
                'Query Results':sorted_results,
                'Best match':best_result,
                'URI for API':uri}
            #print(change_log_results)
            return change_log_results 
    
    def _get_best_auth_match(self,scored):
        '''
        Parses the results of _rank_candidates to determine closets match. Returns only the highest scoring result. 
        '''
        result_list = [[i.get('score',''),i.get('result_heading',''),i.get('auth_uri')] for i in scored if i != 'No results!']
        sorted_results = sorted(result_list,reverse=True)
        best_result = sorted_results[0]
        #print(type(best_result))
        #print(f"Score of best result:{best_result[0]}")
        return best_result
        
    def _get_uri(self,best_result):
        best_score = best_result[0]
        uri = 'N/A'
        if best_score > 80:#threshold for retrieving authority record. if score < 80, no authority retrieved
            uri = best_result[-1]   
        return uri

class CSVManager(object):
    def _get_input_filename(self,input_fname):
        '''Return a string with the input filename minus the file extension (.mrc,.dat,etc.). '''
        fname = '_'.join(input_fname.split('.')[:-1])
        return fname
    
    def read_csv(self,f_name):
        rec_list = []
        with open(f_name,encoding='utf-8') as rf:
            r = csv.reader(rf)
            for i in r:
                rec_list.append(i)
        print(str(len(rec_list)) + ' items to search...')
        return rec_list
    
    def read_csv_with_headings(self,fname):
        out = []
        with open(fname,'r',encoding='utf-8') as rf:
            r = csv.DictReader(rf)
            for i in r:
                clean = {key.strip(): value.strip() for key, value in i.items() if key}
                out.append(clean)
        return out
    
    def write_delimited(self,result_list,fname,header_list): #WRITE CSV
        with open(fname,'w',encoding='utf-8',newline='') as wf:
            w = csv.DictWriter(wf, fieldnames=header_list)
            w.writeheader()
            for i in result_list:
                w.writerow(i)

class MARCHandler(object):

    
    def normalize_field(self,field):
        '''
        Takes PyMARC Field object and returns PyMARC field with non-ascii utf-8 text normalized.

        During write_marc to ensure records can be converetd to MARC-8
        '''
        new_sub_list = []
        field_tag = field.tag
        ind = field.indicators
        for s in field.subfields:
            val = s.value
            c = s.code
            if val.isascii() == False:
                norm = unicodedata.normalize('NFKD',val)
                new_subfield = Subfield(code=c,value=norm)
                new_sub_list.append(new_subfield)
            else:
                new_sub_list.append(s)
        new_field = Field(
            tag = field_tag,
            indicators = ind,
            subfields = new_sub_list)
        return new_field
    
    def write_marc(self,f_name:str,rec_list:list):
        '''
        Takes list of Record objects and file_name and writes .mrc file. 
        '''
        writer = MARCWriter(open(f_name,'wb'))
        for rec in rec_list:
            try:
                lcnaf_leader = rec.leader
                rec_edit = Record()
                rec_edit.leader = lcnaf_leader
                fields = rec.fields
                for f in fields:
                    if f.is_control_field() == False:
                        encoded_field = self.normalize_field(f)
                        rec_edit.add_field(encoded_field)
                    else:
                        rec_edit.add_field(f)
                writer.write(rec_edit)        
            except WriteNeedsRecord:
                print("Non record passed to MARCWriter!")
                pass
        writer.close()        
    
    def read_marc(self,f_name):
        '''
        Take binary MARC file and return list of Record objects.
        NOTE: hides all utf-8 errors/warnings and converts record to utf-8 upon reading.
        '''
        rec_list = []
        #with open(f_name,'rb') as rf:
        reader = MARCReader(open(f_name, 'rb'), to_unicode=True,utf8_handling='ignore',hide_utf8_warnings=False)
        for rec in reader:
            rec_list.append(rec)
        return rec_list
    

        
class AuthController(object):
    def __init__(self,parser:LCParser,api_handler:APIHandler,csv_manager:CSVManager,marc_handler:MARCHandler):
        self.parser = parser
        self.api_handler = api_handler
        self.csv_manager = csv_manager
        self.marc_handler = marc_handler
    
    def control_sysgens(self,csv_path:str):
        print(f"Starting report generation using data from: {csv_path}")
        out_file_name = csv_path.split('.')[0] + '_changelog.csv'
        auth_file_name = csv_path.split('.')[0] + '_auths.mrc'
        report_start = time.monotonic()
        query_items = self.csv_manager.read_csv_with_headings(csv_path)
        print(f'{len(query_items)} names to search!')
        out_list = []
        auth_list = []
        #auths_returned = []
        count = 0
        for item in query_items:
            count += 1
            if count% 25 == 0:
                print(f"Searching record #{count}")
            tag = item.get('marc_tag','')
            heading = item.get('heading','')
            search_field = self.api_handler._build_search_field(tag,heading)
            subfields_in_search_field = list(search_field.subfields_as_dict().keys())
            if 'x' in subfields_in_search_field or 'x' in subfields_in_search_field:
                parsed_results=self.parser._unsearched_query_results(search_field)
            else:
                query_results = self.api_handler.search_lcnaf(search_field)
                #print(f'Results:{query_results}')
                #print(f'Search term:{heading}')
                parsed_results = self.parser.parse_lcnaf_results(query_results,tag,search_field)
                uri = parsed_results['URI for API']
                #print(f"URI from original search{uri}")
                if uri != 'N/A':
                    record = self.api_handler._get_MARC_from_URI(uri)
                    auth_list.append(record)
            out_list.append(parsed_results)
        self.csv_manager.write_delimited(out_list,out_file_name,out_list[0].keys())
        #print(auth_list)
        print(f"{len(auth_list)} authority records retrieved!")
        self.marc_handler.write_marc(auth_file_name,auth_list)
        report_end = time.monotonic()
        report_runtime = timedelta(seconds=report_end-report_start)
        print(f"Total runtime:{report_runtime}")